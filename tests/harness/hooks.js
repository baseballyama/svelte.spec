/**
 * Node module customization hooks used by the harness.
 *
 * Every module loaded for a test belongs to a *graph*, `client` or `server`, recorded as the
 * `svelte-graph` query parameter of its URL. The graph is inherited by everything a module
 * imports, so the client and server module graphs (including shared files of the runtime package
 * and its dependencies such as `esm-env`) are separate module instances, each resolved with the
 * right export conditions:
 *
 *   client: `browser` + (`development` | `production`)
 *   server:              (`development` | `production`)
 *
 * Bare `svelte` and `svelte/*` imports made by test files and compiled output (anything under
 * tests/) are redirected to the adapter's runtime package (`adapter.packageName`), resolved from
 * the adapter module's location.
 *
 * Compiled components keep their source file names (`Foo.svelte`, `foo.svelte.ts`) in
 * tests/.output, so relative imports between them work unchanged; the load hook treats those files
 * as ES modules.
 *
 * A special specifier `spec-graph:<graph>:<specifier>` lets the harness import the runtime of the
 * implementation under test into a given graph, e.g. `spec-graph:client:svelte`.
 */
import { registerHooks } from 'node:module';
import { readFileSync } from 'node:fs';
import { fileURLToPath, pathToFileURL } from 'node:url';
import path from 'node:path';

const GRAPH_PARAM = 'svelte-graph';
const OWN_CONDITIONS = new Set(['browser', 'development', 'production']);

let installed = false;

/**
 * @param {string | undefined} url
 * @returns {'client' | 'server' | null}
 */
export function graphOf(url) {
	if (!url || !url.startsWith('file:')) return null;
	const q = url.indexOf('?');
	if (q === -1) return null;
	const g = new URLSearchParams(url.slice(q + 1)).get(GRAPH_PARAM);
	return g === 'client' || g === 'server' ? g : null;
}

/**
 * Appends the graph marker to a file URL.
 * @param {string} url
 * @param {'client' | 'server'} graph
 */
export function withGraph(url, graph) {
	const u = new URL(url);
	u.searchParams.set(GRAPH_PARAM, graph);
	return u.href;
}

/**
 * @param {{ adapterUrl: string, packageName: string, dev: boolean, testsRoot: string }} options
 */
export function installHooks({ adapterUrl, packageName, dev, testsRoot }) {
	if (installed) throw new Error('hooks already installed');
	installed = true;

	const tests_prefix = pathToFileURL(path.resolve(testsRoot)).href + '/';
	const output_prefix = tests_prefix + '.output/';

	/**
	 * @param {string[]} base
	 * @param {'client' | 'server'} graph
	 */
	const conditions_for = (base, graph) => {
		const c = base.filter((x) => !OWN_CONDITIONS.has(x));
		if (graph === 'client') c.push('browser');
		c.push(dev ? 'development' : 'production');
		return c;
	};

	/**
	 * @param {string} specifier
	 */
	const is_svelte_bare = (specifier) => specifier === 'svelte' || specifier.startsWith('svelte/');

	registerHooks({
		resolve(specifier, context, nextResolve) {
			/** @type {'client' | 'server' | null} */
			let graph;
			let parentURL = context.parentURL;

			if (specifier.startsWith('spec-graph:')) {
				const rest = specifier.slice('spec-graph:'.length);
				const i = rest.indexOf(':');
				graph = /** @type {'client' | 'server'} */ (rest.slice(0, i));
				specifier = rest.slice(i + 1);
				if (is_svelte_bare(specifier)) {
					specifier = packageName + specifier.slice('svelte'.length);
				}
				parentURL = withGraph(adapterUrl, graph);
			} else {
				graph = graphOf(parentURL);
				if (!graph) return nextResolve(specifier, context);

				if (is_svelte_bare(specifier) && parentURL?.startsWith(tests_prefix)) {
					specifier = packageName + specifier.slice('svelte'.length);
					// Node caches resolution by specifier + parentURL and ignores conditions, so the
					// parent must differ per graph or the server graph may get the browser build.
					parentURL = withGraph(adapterUrl, graph);
				}
			}

			const result = nextResolve(specifier, {
				...context,
				parentURL,
				conditions: conditions_for(context.conditions ?? ['node', 'import'], graph)
			});

			if (result.url.startsWith('file:') && !/\.(cjs|json|node|wasm)(\?|$)/.test(result.url)) {
				return { ...result, url: withGraph(result.url, graph) };
			}
			return result;
		},

		load(url, context, nextLoad) {
			if (url.startsWith(output_prefix) && graphOf(url)) {
				const pathname = new URL(url).pathname;
				if (pathname.endsWith('.svelte') || pathname.endsWith('.svelte.ts')) {
					return {
						format: 'module',
						source: readFileSync(fileURLToPath(url), 'utf-8'),
						shortCircuit: true
					};
				}
			}
			return nextLoad(url, context);
		}
	});
}

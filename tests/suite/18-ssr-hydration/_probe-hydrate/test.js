import { defineTest } from '#harness';
export default defineTest({
	spec: ['x'], description: 'probe', kind: 'runtime', modes: ['hydrate'], compileOptions: { dev: true },
	runtimeWarnings: undefined,
	async test({ target, instance, warnings, document, logs }) {
		const out = [];
		const html = target.innerHTML;
		const { hydrate, mount, unmount, flushSync, Self } = instance.api;
		const fresh = (h) => { const d = document.createElement('div'); d.innerHTML = h; document.body.appendChild(d); return d; };
		globalThis.__probe_client = true;
		const tryit = (name, h, opts = {}) => {
			const d = fresh(h);
			const before = warnings.length;
			let res;
			try { const i = hydrate(Self, { target: d, ...opts }); flushSync(); res = 'ok '; } catch (e) { res = 'throw ' + e.message.split('\n')[0]; }
			out.push(name + ': ' + res + ' | ' + d.innerHTML + ' | warn=' + warnings.slice(before).join(','));
		};
		tryit('user', html, { props: { mode: 'user' } });
		tryit('svelte', html, { props: { mode: 'svelte' } });
		tryit('extra-norecover', html.replace('</button>', '</button><i>x</i>'), { recover: false });
		tryit('nested-markers', html.replace('<!--]-->', '<!--]--><!--[--><p>x</p><!--]-->'));
		tryit('wrapped', '<div>' + html + '</div>');
		console.error(JSON.stringify(out, null, 1));
		globalThis.__probe_client = false;
	}
});

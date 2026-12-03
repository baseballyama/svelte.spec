<script>
	import { installInert } from './inert.js';
	import { cubicInOut, linear } from 'svelte/easing';

	installInert();

	const T = ["div","section","article"];
	/** @param {string} id @param {string} what */
	const log = (id, what) => console.log(`${id}@${performance.now()}:${what}`);
	/** @param {number} t */
	const r = (t) => Math.round(t * 10000) / 10000;

	/** @param {Element} node */
	const c0 = (node) => ({ delay: 30, duration: 150, easing: cubicInOut, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node */
	const c1 = (node) => ({ delay: 0, duration: 100, easing: linear, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node */
	const c2 = (node) => ({ delay: 0, duration: 100, easing: cubicInOut });

	/** @param {Element} node @param {any} p @param {{ direction: string }} o */
	function t0(node, p, o) {
		log(node.id, 'call 0 ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);
		const c = [c0][typeof p === 'number' ? p : 0] ?? c0;
		return c(node);
	}

	/** @param {Element} node @param {any} p @param {{ direction: string }} o */
	function t1(node, p, o) {
		log(node.id, 'call 1 ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);
		const c = [c1][typeof p === 'number' ? p : 0] ?? c1;
		return c(node);
	}

	/** @param {Element} node @param {any} p @param {{ direction: string }} o */
	function t2(node, p, o) {
		log(node.id, 'call 2 ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);
		const c = [c2][typeof p === 'number' ? p : 0] ?? c2;
		return c(node);
	}

	let v0 = $state([3,4]);
	let v1 = $state(3);
	let v2 = $state([1]);
	let v3 = $state(t0);
	let v4 = $state(0);
	let v5 = $state(t1);
	let v6 = $state(1);
	let v7 = $state(t2);
	let v8 = $state(false);
</script>

<button onclick={() => { v6 = 1; }}>s0</button>
<button onclick={() => { v8 = true; }}>s1</button>
<button onclick={() => { v8 = true; }}>s2</button>

<output>
	<svelte:boundary>
		{#each v0 as k0 (k0)}
			<div id="e1-{k0}" {@attach (node) => () => log(node.id, 'teardown ' + v1)}>
				{#each v2 as k1 (k1)}
					<div id="e2-{k0}-{k1}" transition:v3|global={v4} onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>
						{#if v8}
							<p id="e3-{k0}-{k1}" in:v5={v6} out:v7 onintrostart={(e) => log(e.currentTarget.id, 'introstart')} onintroend={(e) => log(e.currentTarget.id, 'introend')} onoutrostart={(e) => log(e.currentTarget.id, 'outrostart')} onoutroend={(e) => log(e.currentTarget.id, 'outroend')}>3</p>
						{/if}
					</div>
				{/each}
			</div>
		{/each}
		{#snippet failed()}<p id="failed">failed</p>{/snippet}
	</svelte:boundary>
</output>

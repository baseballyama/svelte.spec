<script>
	import { installInert } from './inert.js';
	import { linear } from 'svelte/easing';

	installInert();

	/** @param {Element} node @param {string} what */
	const log = (node, what) => console.log(`${node.id}@${performance.now()}:${what}`);
	const c0 = { delay: 0, duration: 100, easing: linear, css: (/** @type {number} */ t) => `opacity: ${t}` };
	const c1 = { delay: 0, duration: 80, easing: linear, css: (/** @type {number} */ t) => `opacity: ${t}` };
	/** @param {Element} node */
	function f(node) {
		log(node, 'call');
		return c0;
	}
	/** @param {Element} node @param {{ from: DOMRect, to: DOMRect }} rects */
	function a(node, { from, to }) {
		log(node, 'anim ' + from.top + ' ' + to.top);
		return c1;
	}

	let v0 = $state([1,3,4]);
</script>

<button onclick={() => { v0 = []; }}>s0</button>
<button onclick={() => { v0 = [2,4,1]; }}>s1</button>
<button onclick={() => { v0 = []; }}>s2</button>
<button onclick={() => { v0 = [1,4]; }}>s3</button>

<output>
	{#each v0 as k0 (k0)}
		<p id="e1-{k0}" animate:a transition:f onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>1</p>
	{:else}
		<p id="e2" animate:a transition:f onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>2</p>
		<p id="e3" animate:a transition:f onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>3</p>
	{/each}
	<hr />
</output>

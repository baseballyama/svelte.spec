<script>
	import { f, log } from './trace.js';

	const T = ['', 'div', 'section'];
	let { a, b } = $props();
</script>

<svelte:element this={T[a[0]]} id="e10" transition:f|global onintrostart={log} onintroend={log} onoutrostart={log} onoutroend={log}>
<p id="e9" transition:f|local onintrostart={log} onintroend={log} onoutrostart={log} onoutroend={log}></p>
{#if b[0]}
<p id="e1" transition:f onintrostart={log} onintroend={log} onoutrostart={log} onoutroend={log}></p>
<p id="e2" transition:f|local onintrostart={log} onintroend={log} onoutrostart={log} onoutroend={log}></p>
<p id="e3" transition:f|foo onintrostart={log} onintroend={log} onoutrostart={log} onoutroend={log}></p>
<p id="e4" transition:f|global onintrostart={log} onintroend={log} onoutrostart={log} onoutroend={log}></p>
<p id="e5" transition:f|local|global onintrostart={log} onintroend={log} onoutrostart={log} onoutroend={log}></p>
<p id="e6" transition:f|foo|global onintrostart={log} onintroend={log} onoutrostart={log} onoutroend={log}></p>
<p id="e7" in:f|global out:f onintrostart={log} onintroend={log} onoutrostart={log} onoutroend={log}></p>
<p id="e8" in:f out:f|global onintrostart={log} onintroend={log} onoutrostart={log} onoutroend={log}></p>
{/if}
</svelte:element>

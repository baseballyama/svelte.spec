<script>
	import Box from './Box.svelte';
	export let depth = undefined;
	export let slot = undefined;
	let n = 0;
</script>

<div>{depth}{slot}{n}<slot />{#if depth > 0}<svelte:self depth={depth - 1}>from {depth} {n}</svelte:self><Box><svelte:self slot="x" depth={0}>boxed {n}</svelte:self></Box>{/if}<button onclick={() => { n += 1 }}>x</button></div>

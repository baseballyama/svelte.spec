<svelte:options runes={true} />

<script>
	import B from './B.svelte';
	let v0;
	let v1;
	let v2;
	let v3;
	let v4;
	export const get = () => [v0, v1, v2, v3, v4];
</script>

<p bind:this={v0}></p>
<div><section><p bind:this={v1}></p></section></div>
<B bind:this={v2} />
<B><p bind:this={v3}></p></B>
{#snippet s()}<p bind:this={v4}></p>{/snippet}
{@render s()}

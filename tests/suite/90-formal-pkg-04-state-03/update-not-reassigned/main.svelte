<svelte:options runes={true} />

<script>
	let v0;
	let v1;
	let v2;
	let v3;
	let o = {};
	o.x = 1;
</script>

{v0}
{@html v1}
<p title={v2}>x</p>
<p title="a{v3}">x</p>
<p bind:this={o.p}>{o.x}</p>

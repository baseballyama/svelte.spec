<script>
	const p = $state({ a: 'p' });
	const f = { a: 'f' };
	const ignored = { a: 'i' };
	const outside = { a: null };
	const inside = { a: null };
	let show = $state(true);

	export const names = () => [outside.a.tagName, inside.a.tagName];
</script>

<input bind:value={p.a} />
<input bind:value={() => f.a, (v) => (f.a = v)} />
<!-- svelte-ignore binding_property_non_reactive -->
<input bind:value={ignored.a} />
<p bind:this={outside.a}></p>
{#if show}<b bind:this={inside.a}></b>{/if}

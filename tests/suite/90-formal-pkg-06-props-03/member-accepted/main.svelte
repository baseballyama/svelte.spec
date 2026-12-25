<script>
	let { a, ...rest } = $props();
	const o = { $$x: 1 };
	export const f = () => [rest['$$slots'], rest[`$$x`], rest.$foo, rest.x$$, rest.x.$$y, a.$$x, o.$$x];
	export const g = (rest) => rest.$$x;
</script>

<p>{rest['$$events']}{a.$$x}{String(() => rest.$foo)}</p>
{#each [{}] as rest}{rest.$$x}{/each}

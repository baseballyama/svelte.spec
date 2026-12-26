<script>
	const cell = (...items) => items;
	let a = $state({ x: cell(), 1: cell() });
	let k = $state("x");
	let l = $state("x");

	export const read = () => [a.x, a[1]];
	export const actions = [

	];
</script>

<input type="checkbox" bind:group={a.x} value={"0"} />
<input type="checkbox" bind:group={a["x"]} value={"1"} />
<input type="checkbox" bind:group={a[k]} value={"2"} />
<input type="checkbox" bind:group={a[l]} value={"3"} />
{#if true}<input type="checkbox" bind:group={a.x} value={"4"} />
<input type="checkbox" bind:group={a[k]} value={"5"} />{/if}
{#if true}{@const b = a}<input type="checkbox" bind:group={b.x} value={"6"} />
<input type="checkbox" bind:group={b.x} value={"7"} />{/if}
{#if true}{@const b = a}<input type="checkbox" bind:group={b.x} value={"8"} />{/if}
{#each ["9"] as v}<input type="checkbox" bind:group={a.x} value={v} />{/each}
<input type="checkbox" bind:group={a["x"]} value={"10"} />
<input type="checkbox" bind:group={a[l]} value={"11"} />
<input type="checkbox" bind:group={a[1]} value={"12"} />
<input type="checkbox" bind:group={a["1"]} value={"13"} />
<input type="checkbox" bind:group={a[1]} value={"14"} />

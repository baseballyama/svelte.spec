<svelte:options runes={true} />

<script>
	let v0;
	let v1;
	let v2;
	let v3;
	let v4;
	let v5;
	let v6;
	let v7;
	let v8;
	let v9;
	let v10;
	let v11;
	let v12;
	let v13;
	let v14;
	let v15;
	let v16;
	let v17;
	let v18;
	let v19;
	let v20;
	let v21;
	let v22;
	export function set(x) {
		v0 = x;
		v1 = x;
		v2 = x;
		v3 = x;
		v4 = x;
		v5 = x;
		v6 = x;
		v7 = x;
		v8 = x;
		v9 = x;
		v10 = x;
		v11 = x;
		v12 = x;
		v13 = x;
		v14 = x;
		v15 = x;
		v16 = x;
		v17 = x;
		v18 = x;
		v19 = x;
		v20 = x;
		v21 = x;
		v22 = x;
	}
</script>

{v0}
{@html v1}
<p title={v2}>x</p>
<p title="a{v3}">x</p>
<p {...v4}>x</p>
<p {@attach v5}>x</p>
<p use:v6>x</p>
<p transition:v7>x</p>
<p class:a={v8}>x</p>
<p class:v9>x</p>
<p style:color={v10}>x</p>
<p style:v11>x</p>
<button onclick={v12}>x</button>
{#if v13}x{/if}
{#each v14 as x}{x}{/each}
{#each [1] as x (v15)}{x}{/each}
{#await v16}x{/await}
{#key v17}x{/key}
{#if true}{@const c = v18}{c}{/if}
{#snippet sv19()}{v19}{/snippet}
<svelte:element this={v20}>x</svelte:element>
<v21.B />
{[v22].map((x) => x)}

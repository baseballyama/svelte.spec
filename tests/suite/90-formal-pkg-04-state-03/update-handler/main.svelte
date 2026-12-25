<svelte:options runes={true} />

<script>
	let a = 0, b = 0, c = 0, d = 0, e = 0;
	const f = (g) => g();
	export const get = () => [a, b, c, d, e];
</script>

<button onclick={() => a++}>x</button>
<button onclick={function () { b = b + 1; }}>x</button>
<p {@attach () => { c = 1; }}>{f(() => c)}</p>
<input bind:value={() => d, (v) => (d = v)} />
<p bind:this={() => e, (v) => (e = v)}></p>
{#if true}<button onclick={() => (a = 1)}>x</button>{/if}

<script>
	let v = false;
	let s = 'a b';
	let el = null;
	let em = null;
	let en = null;
	let w = false;
	const steps = [
		() => {},
		() => { v = true; },
		() => { s = 'c'; },
		() => { v = false; s = 'a'; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<input class="a k" bind:value={s} class:a={v}>
<p bind:this={el} on:click|once={() => {}} class={s} class:a={v} style:color={s} title={s}></p>
<details bind:open={w} {...{ class: s }} bind:this={em} class:a={!v}></details>
<svelte:element this={'p'} bind:this={en} class={s} class:a={v} style:color="red"></svelte:element>

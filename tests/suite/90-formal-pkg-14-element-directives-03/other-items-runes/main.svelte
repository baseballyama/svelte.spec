<script>
	let v = $state(false);
	let s = $state('a b');
	let el = $state(null);
	let em = $state(null);
	let en = $state(null);
	let w = $state(false);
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
<p bind:this={el} onclick={null} class={s} class:a={v} style:color={s} title={s}></p>
<details bind:open={w} {...{ class: s }} bind:this={em} class:a={!v}></details>
<svelte:element this={'p'} bind:this={en} class={s} class:a={v} style:color="red"></svelte:element>

<script>
	let t = $state('div');
	let v = $state(true);
	let c = $state('a');
	const steps = [
		() => {},
		() => { t = 'article'; v = false; },
		() => { t = 'section'; c = null; },
		() => { t = 'b'; v = true; },
		() => { t = 'svg'; v = false; },
		() => { t = 'i'; c = ['a', 'k']; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<svelte:element this={t} class={c} class:a={v}><p class="a" class:a={v}></p><p class={c} class:a={v}></p><p {...{ class: c }} class:a={v}></p></svelte:element>
<svelte:element this={t} {...{ class: c }} class:a={v}></svelte:element>
<svelte:element this={t} class:a={v}></svelte:element>

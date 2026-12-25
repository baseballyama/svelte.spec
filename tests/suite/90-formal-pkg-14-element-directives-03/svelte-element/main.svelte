<script>
	let t = $state('p');
	let v = $state(true);
	let c = $state('b k');
	const steps = [
		() => {},
		() => { v = false; },
		() => { t = 'div'; },
		() => { t = null; v = true; },
		() => { t = 'section'; c = ['a', 'm']; },
		() => { v = false; },
		() => { t = 'svg'; v = true; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<svelte:element this={t} class={c} class:a={v} class:b={!v}><p class:a={v}></p></svelte:element>
<svelte:element this={t} {...{ class: c }} class:a={v}></svelte:element>

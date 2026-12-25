<script>
	let v = $state(false);
	let c = $state('a b');
	const steps = [
		() => {},
		() => { v = true; },
		() => { c = { c: true }; },
		() => { v = false; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<svg class="s a" class:a={v}><g class:a={v} class:b={!v}></g><foreignObject class={c} class:a={v}><p class={c} class:a={v}></p></foreignObject></svg>
<math class:a={v}><mi class={c} class:a={v}></mi></math>
<svelte:element this={'svg'} class={c} class:a={v}></svelte:element>

<script>
	let v = $state(false);
	let c = $state('a b');
	const steps = [
		() => {},
		() => { c = ['a', ['b', { a: true, c: 1 }], null]; },
		() => { v = true; },
		() => { c = { a: false, b: true }; },
		() => { v = false; },
		() => { c = { a: true, b: false, z: 1 }; },
		() => { c = null; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p class={c} class:a={v}></p>
<p class="{c}" class:q={v}></p>
<p class={['k', c]} class:a={v} class:k={!v}></p>
<p class={{ a: v, b: !v, 'c d': true }} class:a={!v} class:c={v}></p>
<svelte:element this={'p'} class={c} class:a={v}></svelte:element>

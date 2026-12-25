<script>
	let x = $state(false);
	let y = $state(true);
	const steps = [
		() => {},
		() => { x = true; },
		() => { y = false; },
		() => { x = false; y = true; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p class="a b" class:a={x} class:b={y}></p>
<p class:a={x} class="a b" class:b={y}></p>
<p class:a={x} class:b={y} class="a b"></p>
<p class:b={y} class={'a b k'} class:a={x}></p>
<p class:a={x} {...{ class: 'a b k' }} class:b={y}></p>
<svelte:element this={'p'} class:a={x} class="a b" class:b={y}></svelte:element>

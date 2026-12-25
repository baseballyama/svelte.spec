<script>
	let v = $state(false);
	let c = $state(null);
	const steps = [
		() => {},
		() => { v = true; },
		() => { c = 'k'; },
		() => { v = false; },
		() => { c = null; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p class:a={v}></p>
<p class="a" class:a={v}></p>
<p class={c} class:a={v}></p>
<p {...{ class: c }} class:a={v}></p>
<b class="a" class:a={v}></b>
<svelte:element this={'p'} class={c} class:a={v}></svelte:element>

<style>
	p { color: red; }
</style>

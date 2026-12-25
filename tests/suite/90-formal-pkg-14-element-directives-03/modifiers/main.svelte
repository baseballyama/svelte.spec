<script>
	let v = $state(true);
	const steps = [
		() => {},
		() => { v = false; },
		() => { v = true; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p class:v|m class:b|m|n={!v} class="b"></p>
<p class:a|important|a={v} class:b|global={!v}></p>
<p {...{}} class:v|once></p>
<svelte:element this={'p'} class:v|m|m></svelte:element>

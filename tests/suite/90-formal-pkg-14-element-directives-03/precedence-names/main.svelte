<script>
	let v = $state(false);
	const steps = [
		() => {},
		() => { v = true; },
		() => { v = false; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p class="a aa a-a A b-a a_b" class:a={v}></p>
<p class="aa a a" class:a={v} class:A={!v}></p>
<p class="ab" class:a={v} class:b={!v}></p>

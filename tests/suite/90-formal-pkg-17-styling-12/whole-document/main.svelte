<script>
	import One from './One.svelte';
	import Two from './Two.svelte';
	let on = $state.raw(true);
	const steps = [
		() => {  },
		() => { on = false; },
		() => { on = true; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p>a</p><b>b</b><One {on} /><Two />

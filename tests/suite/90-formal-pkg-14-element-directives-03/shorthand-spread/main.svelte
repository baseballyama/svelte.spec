<script>
	import { writable } from 'svelte/store';
	let active = $state(true);
	const live = writable(false);
	const steps = [
		() => {},
		() => { active = ''; live.set(1); },
		() => { live.set(null); }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p {...{ class: '$live k' }} class:$live class:active></p>

<script>
	import { writable } from 'svelte/store';
	let active = $state(true);
	const live = writable(false);
	const steps = [
		() => {},
		() => { active = ''; live.set('x'); },
		() => { live.set(null); },
		() => { active = 1; },
		() => { live.set([]); }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p class:active></p>
<p class:active={active}></p>
<p class="active k" class:active class:$live></p>
<p class="active k" class:active={active} class:$live={$live}></p>
<svelte:element this={'p'} class:$live class:active></svelte:element>

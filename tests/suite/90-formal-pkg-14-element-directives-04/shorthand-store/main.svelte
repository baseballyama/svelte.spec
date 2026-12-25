<script>
	import { writable } from 'svelte/store';
	let color = $state('red');
	const live = writable('red');
	const steps = [
		() => {},
		() => { color = null; live.set(null); },
		() => { live.set('blue'); }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p style:$live style:color></p>
<p style="color: blue; left: 1px" style:$live|important></p>
<p {...{ style: 'left: 1px' }} style:$live style:color></p>
<svelte:element this={'p'} style:$live style:color></svelte:element>

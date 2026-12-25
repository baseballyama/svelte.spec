<script>
	import { writable } from 'svelte/store';
	let color = $state('red');
	let Top = $state('2px');
	const live = writable('red');
	const steps = [
		() => {},
		() => { color = ''; live.set('blue'); },
		() => { Top = null; live.set(null); },
		() => { color = 'green'; },
		() => { live.set('green'); }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p style:color></p>
<p style:color={color}></p>
<p style="color: blue; top: 1px" style:color|important style:Top></p>
<p style="color: blue; top: 1px" style:color|important={color} style:top={Top}></p>
<p style:$live={$live} style:color={$live}></p>
<svelte:element this={'p'} style:color style:Top></svelte:element>

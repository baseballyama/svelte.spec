<script>
	import { on } from 'svelte/events';
	let button;
	$effect(() => {
		const parent = button.parentElement;
		const offs = [
			on(parent, 'click', () => console.log('managed parent')),
			on(button, 'click', () => console.log('managed same'))
		];
		const native = () => console.log('native same');
		button.addEventListener('click', native);
		return () => {
			offs.forEach((off) => off());
			button.removeEventListener('click', native);
		};
	});
</script>

<section><button bind:this={button} onclick={() => console.log('delegated same')}>b</button></section>

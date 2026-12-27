<script>
	let o = $state.raw({});
	let c = $state.raw('k');
	const steps = [
		() => {  },
		() => { o = { class: 'x' }; },
		() => { c = null; },
		() => { o = { class: null }; },
		() => { o = { class: 'y', title: 't' }; },
		() => { o = { title: 'u' }; c = 'k'; },
		() => { o = { class: '' }; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p {...o}></p>
<p class="a" {...o}></p>
<p {...o} class={c}></p>
<p {...o} class:on={c}></p>
<svelte:element this={'p'} {...o}></svelte:element>

<style>
	p { color: rgb(1, 2, 3); }
</style>

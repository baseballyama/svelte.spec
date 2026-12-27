<script>
	let c = $state.raw('x');
	const steps = [
		() => {  },
		() => { c = 'y z'; },
		() => { c = ''; },
		() => { c = null; },
		() => { c = undefined; },
		() => { c = ['a', { b: true }]; },
		() => { c = { x: false }; },
		() => { c = ' '; },
		() => { c = 'x'; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p class={c}></p>
<p class="a {c}"></p>
<p id="i" class={c} title="t"></p>
<svg><g class={c}></g></svg>
<svelte:element this={'p'} class={c}></svelte:element>
<b class={c}></b>

<style>
	p { color: rgb(1, 2, 3); }
	g { color: rgb(1, 2, 3); }
</style>

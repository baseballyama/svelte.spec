<script>
	let v = $state.raw(false);
	let c = $state.raw('a');
	const steps = [
		() => {  },
		() => { v = true; },
		() => { c = null; },
		() => { v = false; },
		() => { c = 'a c'; },
		() => { v = true; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p class:a={v}></p>
<p class="a b" class:a={v} class:b={!v}></p>
<p class={c} class:a={v}></p>
<p class="{c}" class:svelte={v} class:svelte-1={!v}></p>
<svelte:element this={'p'} class={c} class:a={v}></svelte:element>

<style>
	p { color: rgb(1, 2, 3); }
</style>

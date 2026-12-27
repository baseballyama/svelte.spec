<script>
	let x = $state.raw(false);
	let y = $state.raw(false);
	let z = $state.raw(false);
	const steps = [
		() => {  },
		() => { x = 1; },
		() => { x = ''; y = true; },
		() => { z = true; },
		() => { y = null; },
		() => { x = true; },
		() => { x = false; y = true; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p>a</p>
{#if x}
	<style>p { color: rgb(1, 1, 1); }</style>
{:else if y}
	<div>{#if z}<style>p { color: rgb(2, 2, 2); }</style>{/if}</div>
{:else}
	<style>p { color: rgb(3, 3, 3); }</style>text
{/if}

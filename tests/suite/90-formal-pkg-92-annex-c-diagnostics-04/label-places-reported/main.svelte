<script>
	let { x, tag, rest, Comp } = $props();
	let v = $state();
	function f() {}
</script>

<label><b><i><b>x</b></i></b></label>
<label>x <b></b><b>x</b></label>
<label>{#if x}<b>x</b>{/if}</label>
<label>{#if x}x{:else if tag}<b>x</b>{/if}</label>
<label>{#if x}x{:else}<b>x</b>{/if}</label>
<label>{#each x as y}<b>x</b>{/each}</label>
<label>{#each x as y}x{:else}<b>x</b>{/each}</label>
<label>{#await x}<b>x</b>{/await}</label>
<label>{#await x}x{:then}<b>x</b>{/await}</label>
<label>{#await x then y}<b>x</b>{/await}</label>
<label>{#await x}x{:catch}<b>x</b>{/await}</label>
<label>{#key x}<b>x</b>{/key}</label>
<label>{#snippet s()}<b>x</b>{/snippet}</label>
<label><svelte:boundary><b>x</b></svelte:boundary></label>
<label><svelte:boundary>{#snippet failed()}<b>x</b>{/snippet}</svelte:boundary></label>
<label><b><i>{#if x}{#key x}<b>x</b>{/key}{/if}</i></b></label>

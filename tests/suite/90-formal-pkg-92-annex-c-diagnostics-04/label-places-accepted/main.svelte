<script>
	let { x, tag, rest, Comp } = $props();
	let v = $state();
	function f() {}
</script>

<label><b><i><input></i></b></label>
<label><b><i>{@render x()}</i></b></label>
<label>x <b></b><input></label>
<label>x <b></b>{@render x()}</label>
<label>{#if x}<input>{/if}</label>
<label>{#if x}{@render x()}{/if}</label>
<label>{#if x}x{:else if tag}<input>{/if}</label>
<label>{#if x}x{:else if tag}{@render x()}{/if}</label>
<label>{#if x}x{:else}<input>{/if}</label>
<label>{#if x}x{:else}{@render x()}{/if}</label>
<label>{#each x as y}<input>{/each}</label>
<label>{#each x as y}{@render x()}{/each}</label>
<label>{#each x as y}x{:else}<input>{/each}</label>
<label>{#each x as y}x{:else}{@render x()}{/each}</label>
<label>{#await x}<input>{/await}</label>
<label>{#await x}{@render x()}{/await}</label>
<label>{#await x}x{:then}<input>{/await}</label>
<label>{#await x}x{:then}{@render x()}{/await}</label>
<label>{#await x then y}<input>{/await}</label>
<label>{#await x then y}{@render x()}{/await}</label>
<label>{#await x}x{:catch}<input>{/await}</label>
<label>{#await x}x{:catch}{@render x()}{/await}</label>
<label>{#key x}<input>{/key}</label>
<label>{#key x}{@render x()}{/key}</label>
<label>{#snippet s()}<input>{/snippet}</label>
<label>{#snippet s()}{@render x()}{/snippet}</label>
<label><svelte:boundary><input></svelte:boundary></label>
<label><svelte:boundary>{@render x()}</svelte:boundary></label>
<label><svelte:boundary>{#snippet failed()}<input>{/snippet}</svelte:boundary></label>
<label><svelte:boundary>{#snippet failed()}{@render x()}{/snippet}</svelte:boundary></label>
<label><b><i>{#if x}{#key x}<input>{/key}{/if}</i></b></label>
<label><b><i>{#if x}{#key x}{@render x()}{/key}{/if}</i></b></label>

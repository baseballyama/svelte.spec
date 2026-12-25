<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<dialog><input AutoFocus={x}></dialog>
<div><dialog><input AutoFocus={x}></dialog></div>
<dialog><dialog><input AutoFocus={x}></dialog></dialog>
<svelte:element this={tag}><input AutoFocus={x}></svelte:element>
<div><svelte:element this={"div"}><input AutoFocus={x}></svelte:element></div>
<dialog>{#if x}<input AutoFocus={x}>{/if}</dialog>
<dialog>{#if x}a{:else if tag}a{:else}<input AutoFocus={x}>{/if}</dialog>
<dialog>{#each x as y}<input AutoFocus={x}>{:else}a{/each}</dialog>
<dialog>{#each x as y}a{:else}<input AutoFocus={x}>{/each}</dialog>
<dialog>{#if x}a{:else if tag}<input AutoFocus={x}>{/if}</dialog>
<dialog>{#await x}<input AutoFocus={x}>{:then}a{/await}</dialog>
<dialog>{#await x}a{:then}<input AutoFocus={x}>{/await}</dialog>
<dialog>{#await x then}<input AutoFocus={x}>{:catch}a{/await}</dialog>
<dialog>{#await x}a{:catch}<input AutoFocus={x}>{/await}</dialog>
<dialog>{#key x}<input AutoFocus={x}>{/key}</dialog>
<dialog><Child><input AutoFocus={x}></Child></dialog>
<dialog><Child>{#snippet s()}<input AutoFocus={x}>{/snippet}</Child></dialog>
<dialog>{#snippet s()}<input AutoFocus={x}>{/snippet}</dialog>
<dialog>{#if x}{#each x as y}<Child>{#key y}<input AutoFocus={x}>{/key}</Child>{/each}{/if}</dialog>
<dialog><svelte:boundary><input AutoFocus={x}></svelte:boundary></dialog>
<template shadowrootmode="open"><slot><dialog><input AutoFocus={x}></dialog></slot></template>

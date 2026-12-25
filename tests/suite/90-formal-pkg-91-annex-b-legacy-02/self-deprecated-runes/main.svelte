<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

{#if e}<svelte:self />{:else}<p>{#key e}<svelte:self />{/key}</p>{/if}
{#each [e] as x}<svelte:self {x} />{:else}<svelte:self />{/each}
{#snippet s()}<svelte:boundary><svelte:self /></svelte:boundary>{/snippet}
<Child><div><svelte:self /></div></Child>
<!-- svelte-ignore svelte_self_deprecated -->
{#if e}<svelte:self><svelte:self /></svelte:self>{/if}

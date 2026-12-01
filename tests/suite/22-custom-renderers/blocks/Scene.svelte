<svelte:options customRenderer="./renderer.js" />
<script>
	let show = $state(true);
	let items = $state(['a', 'b']);
	let key = $state(1);
	let { promise } = $props();
	export function update() { show = false; items = ['b', 'c']; key = 2; }
</script>
<if>{#if show}<yes></yes>{:else}<no></no>{/if}</if>
<each>{#each items as item}<i>{item}</i>{:else}<empty></empty>{/each}</each>
<key>{#key key}<k>{key}</k>{/key}</key>
<await>{#await promise}<p>pending</p>{:then v}<p>{v}</p>{:catch e}<p>{e}</p>{/await}</await>

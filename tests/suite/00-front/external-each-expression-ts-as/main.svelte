<script lang="ts">
	let list: unknown = $state(['a', 'b']);
</script>

<p>{#each list as string[] as item}{item}{/each}|{#each (list as string[]) as item}{item}{/each}</p>

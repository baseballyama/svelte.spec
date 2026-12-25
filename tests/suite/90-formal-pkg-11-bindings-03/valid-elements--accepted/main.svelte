<script>
	let v = $state();
</script>

<svelte:window bind:online={v} />
<svelte:document bind:visibilityState={v} />
<textarea bind:value={v}></textarea>
<details bind:open={v}><summary>a</summary></details>
{#each [1] as x}<video bind:videoWidth={v} bind:paused={v} muted title={x}></video>{/each}
<audio bind:readyState={v}></audio>
<img alt="a" bind:naturalHeight={v} />

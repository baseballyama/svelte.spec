<script>
	let n = $state(0);
</script>

<template><p>{n}</p>{#if n > 0}<b>more</b>{/if}</template>
<button onclick={() => n++}>go</button>

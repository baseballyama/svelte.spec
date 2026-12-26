<script>
	let { x } = $props();
</script>

<template><p>a{x}</p>b<i>c</i></template><div><template></template><template title="t">{#if x}<b>{x}</b>{/if}<template>d</template></template></div>

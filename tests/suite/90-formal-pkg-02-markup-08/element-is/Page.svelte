<script>
	let { x } = $props();
</script>

<p is="m08-a">a</p><p {...{ title: x }} is="m08-b">b</p>{#if x}<b is={'m08-c'} title="t">c</b><i is="m08-d">d</i>{/if}<p>e</p>

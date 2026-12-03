<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<section>{#each [1] as i}<input autofocus><div autofocus>x</div><figcaption>x</figcaption><header role="banner">x</header><footer role="contentinfo">x</footer><dialog autofocus>x</dialog>{/each}</section>

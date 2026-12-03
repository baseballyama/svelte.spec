<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<figure>{#snippet sn()}<input autofocus><div autofocus>x</div><figcaption>x</figcaption><header role="banner">x</header><footer role="contentinfo">x</footer><dialog autofocus>x</dialog>{/snippet}{@render sn()}</figure>

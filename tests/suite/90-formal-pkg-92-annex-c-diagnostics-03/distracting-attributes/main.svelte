<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<blink>x</blink>
<blink {...rest}>x</blink>
<blink aria-hidden="true">x</blink>
<blink role="none">x</blink>
<blink hidden>x</blink>
<blink tabindex="-1">x</blink>
<blink title="t">x</blink>
<blink onfocus={f}>x</blink>
<marquee>x</marquee>
<marquee {...rest}>x</marquee>
<marquee aria-hidden="true">x</marquee>
<marquee role="none">x</marquee>
<marquee hidden>x</marquee>
<marquee tabindex="-1">x</marquee>
<marquee title="t">x</marquee>
<marquee onfocus={f}>x</marquee>

<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-="a">x</div>
<div aria-labeledby="a">x</div>
<div aria-label-="a">x</div>
<div aria-aria-label="a">x</div>
<div ARIA-NOPE="a">x</div>
<div aria-nope={x}>x</div>
<div aria-nope>x</div>
<div aria-labeſ="a">x</div>
<div aria-constructor="a">x</div>
<div aria-nope="a" aria-nah="b">x</div>
<div aria-ınvalid="true">x</div>

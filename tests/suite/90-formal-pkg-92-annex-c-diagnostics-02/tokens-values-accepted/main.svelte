<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<button role="button&#xA0;">x</button>
<button role="link&#xA0;button">x</button>
<button role="link&#x2003;button">x</button>
<button role="link&#xB;button">x</button>
<button role="link&#x2028;button">x</button>
<button role="link&#xFEFF;button">x</button>
<button role="link,button">x</button>
<button role="button-">x</button>
<button role="b&#x1D41;tton">x</button>
<button role="">x</button>
<a href="/" role="lin&#x212A;">x</a>
<a href="/" role="l&#x130;nk">x</a>
<button role>x</button>
<button role={x}>x</button>
<button role="button {x}">x</button>

<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<button role="button">x</button>
<button role="BUTTON">x</button>
<button role="bUTTOn">x</button>
<button role=" button">x</button>
<button role="button ">x</button>
<button role="link  button">x</button>
<button role="link&#9;button">x</button>
<button role="link&#10;button">x</button>
<button role="link&#12;button">x</button>
<button role="link&#13;button">x</button>
<button role="link 	
 button">x</button>
<button role="button button">x</button>
<button role="button BUTTON  button">x</button>
<a href="/" role="LINK">x</a>
<button ROLE="link button">x</button>
<button role="button" ROLE="link button">x</button>
<button Role="none" ROLE="button">x</button>

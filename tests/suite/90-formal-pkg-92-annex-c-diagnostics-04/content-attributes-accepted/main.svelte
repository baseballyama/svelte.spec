<script>
	let { x, tag, rest, Comp } = $props();
	let v = $state();
	function f() {}
</script>

<button aria-label="l"></button>
<h3 aria-label="l"></h3>
<button aria-label=""></button>
<h3 aria-label=""></h3>
<button aria-label={x}></button>
<h3 aria-label={x}></h3>
<button aria-labelledby="i"></button>
<h3 aria-labelledby="i"></h3>
<button aria-labelledby={x}></button>
<h3 aria-labelledby={x}></h3>
<button title="t"></button>
<h3 title="t"></h3>
<button title></button>
<h3 title></h3>
<button {...rest}></button>
<h3 {...rest}></h3>
<button aria-hidden="true"></button>
<button inert></button>
<button inert=""></button>
<button inert="false"></button>
<h3 contenteditable bind:textContent={v}></h3>
<h3 contenteditable bind:innerHTML={v}></h3>
<h3 contenteditable bind:innerText={v}></h3>

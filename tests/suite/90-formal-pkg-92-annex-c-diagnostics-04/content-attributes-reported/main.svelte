<script>
	let { x, tag, rest, Comp } = $props();
	let v = $state();
	function f() {}
</script>

<button ARIA-LABEL="l"></button>
<h3 ARIA-LABEL="l"></h3>
<button Title="t"></button>
<h3 Title="t"></h3>
<button aria-description="l"></button>
<h3 aria-description="l"></h3>
<button alt="a"></button>
<h3 alt="a"></h3>
<h3 aria-hidden="true"></h3>
<button aria-hidden="TRUE"></button>
<h3 aria-hidden="TRUE"></h3>
<button aria-hidden="false"></button>
<h3 aria-hidden="false"></h3>
<button aria-hidden></button>
<h3 aria-hidden></h3>
<button aria-hidden={x}></button>
<h3 aria-hidden={x}></h3>
<button aria-hidden={true}></button>
<h3 aria-hidden={true}></h3>
<button hidden></button>
<h3 hidden></h3>
<h3 inert></h3>
<h3 inert=""></h3>
<h3 inert="false"></h3>
<button inert={x}></button>
<h3 inert={x}></h3>
<button inert={true}></button>
<h3 inert={true}></h3>
<button inert="{x}"></button>
<h3 inert="{x}"></h3>
<button INERT></button>
<h3 INERT></h3>
<button contenteditable></button>
<h3 contenteditable></h3>
<button contenteditable bind:textContent={v}></button>
<button contenteditable bind:innerHTML={v}></button>
<button contenteditable bind:innerText={v}></button>
<button bind:clientWidth={v}></button>
<h3 bind:clientWidth={v}></h3>
<button class:title={x}></button>
<h3 class:title={x}></h3>
<button use:f></button>
<h3 use:f></h3>
<button {@attach f}></button>
<h3 {@attach f}></h3>

<script>
	let { x, tag, rest, Comp } = $props();
	let v = $state();
	function f() {}
</script>

<button></button>
<h2></h2>
<button> </button>
<h2> </h2>
<button>
	</button>
<h2>
	</h2>
<button>&nbsp;</button>
<h2>&nbsp;</h2>
<button>&#xFEFF;&#x3000;</button>
<h2>&#xFEFF;&#x3000;</h2>
<button><b></b></button>
<h2><b></b></h2>
<button><b> &nbsp;</b></button>
<h2><b> &nbsp;</b></h2>
<button><b><i></i></b></button>
<h2><b><i></i></b></h2>
<button><b></b> <i></i></button>
<h2><b></b> <i></i></h2>
<button><template></template></button>
<h2><template></template></h2>
<button><style></style></button>
<h2><style></style></h2>
<button><script></script></button>
<h2><script></script></h2>
<button><textarea></textarea></button>
<h2><textarea></textarea></h2>
<button><b title="t" aria-label="l"></b></button>
<h2><b title="t" aria-label="l"></b></h2>
<button><b {...rest}></b></button>
<h2><b {...rest}></b></h2>
<button><br></button>
<h2><br></h2>
<button><my-element></my-element></button>
<h2><my-element></my-element></h2>
<button><svg><path d="M0 0"></path></svg></button>
<h2><svg><path d="M0 0"></path></svg></h2>
<button><title></title></button>
<h2><title></title></h2>
<button><svelte:element this={tag}></svelte:element></button>
<h2><svelte:element this={tag}></svelte:element></h2>
<button><svelte:element this={'img'} alt="a"></svelte:element></button>
<h2><svelte:element this={'img'} alt="a"></svelte:element></h2>
<button><svelte:element this={'selectedcontent'}></svelte:element></button>
<h2><svelte:element this={'selectedcontent'}></svelte:element></h2>
<button><b popover>x</b></button>
<h2><b popover>x</b></h2>
<button><b popover="auto">x</b></button>
<h2><b popover="auto">x</b></h2>
<button><b popover={x}>x</b></button>
<h2><b popover={x}>x</b></h2>
<button><svelte:element this={tag} popover>x</svelte:element></button>
<h2><svelte:element this={tag} popover>x</svelte:element></h2>
<button><b><i popover>x</i></b></button>
<h2><b><i popover>x</i></b></h2>
<button><img ALT="a"></button>
<h2><img ALT="a"></h2>
<button><img {...rest}></button>
<h2><img {...rest}></h2>
<button><img alt="a" popover></button>
<h2><img alt="a" popover></h2>
<button><b alt="a"></b></button>
<h2><b alt="a"></b></h2>
<button><selectedcontent popover></selectedcontent></button>
<h2><selectedcontent popover></selectedcontent></h2>

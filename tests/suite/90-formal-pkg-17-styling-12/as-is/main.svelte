<script>
	let x = $state.raw('v');
	const steps = [
		() => {  },
		() => { x = 'w'; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<div><style>{x}</style><style>{#if x}a{/if}{@html x}</style></div>
<div><style>b::after { content: "&amp;&lt;<i>\26 "; }</style>{x}</div>
<div><style>/* `${x}` '" */ i {
	color:	red;


	}
  u { }</style></div>
<div><style><!-- a --> <script></script></b> :global(s) { &:hover {} }</style></div>
<div><style></style><style />{x}</div>

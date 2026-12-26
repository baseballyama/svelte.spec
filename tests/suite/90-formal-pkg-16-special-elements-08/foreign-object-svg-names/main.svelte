<script>
	let { t: t_, u: u_ } = $props();
	let t = $state.raw(t_);
	let u = $state.raw(u_);
	export function set(s) {
		({ t, u } = s);
	}
</script>

<svg>
	<foreignObject>
		<svelte:element this={t}>
			<svelte:element this={u}></svelte:element>
		</svelte:element>
	</foreignObject>
</svg>

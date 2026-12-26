<script>
	let { ns: ns_, none: none_, other: other_, year: year_ } = $props();
	let ns = $state.raw(ns_);
	let none = $state.raw(none_);
	let other = $state.raw(other_);
	let year = $state.raw(year_);
	export function set(s) {
		({ ns, none, other, year } = s);
	}
</script>

{#each ns as n}
	<svelte:element this={'Path'} xmlns={n}></svelte:element>
	<svg>
		<svelte:element this={'Path'} xmlns={n}></svelte:element>
	</svg>
{/each}
<svelte:element this={'svg'} xmlns={none}></svelte:element>
<svelte:element this={'svg'} xmlns={other}></svelte:element>
<svelte:element this={'g'} xmlns="{other}"></svelte:element>
<svelte:element this={'g'} xmlns="http://www.w3.org/{year}/svg"></svelte:element>
<svelte:element this={'g'} xmlns="{none}{other}"></svelte:element>
<svelte:element this={'g'} xmlns></svelte:element>

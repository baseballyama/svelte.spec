<script>
	// the first render (on the server) sees 1, the hydrating client render sees 2
	const n = (globalThis.__attr_hydration_srcset_other_element = (globalThis.__attr_hydration_srcset_other_element ?? 0) + 1);
	const srcset = n === 1 ? 'a.png' : 'b.png';
</script>

<p {srcset}>t</p>

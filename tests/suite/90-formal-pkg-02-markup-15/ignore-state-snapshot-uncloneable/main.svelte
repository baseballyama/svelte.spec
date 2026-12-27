<script>
	const f = () => {};
	const sites = [
		() => {
			{
				$state.snapshot(f);
			}
		},
		() => {
			{
				// svelte-ignore state_snapshot_uncloneable
				$state.snapshot(f);
			}
		},
		() => {
			{
				// svelte-ignore hydration_html_changed
				$state.snapshot(f);
			}
		},
		() => {
			{
				//svelte-ignore hydration_html_changed, state_snapshot_uncloneable prose
				$state.snapshot(f);
			}
		},
		() => {
			{
				// svelte-ignore hydration_html_changed state_snapshot_uncloneable
				$state.snapshot(f);
			}
		},
		() => {
			{
				// svelte-ignore: state_snapshot_uncloneable
				$state.snapshot(f);
			}
		},
		() => {
			{
				// other
				// svelte-ignore state_snapshot_uncloneable
				$state.snapshot(f);
			}
		},
		() => {
			// svelte-ignore state_snapshot_uncloneable
			{
				$state.snapshot(f);
			}
		},
		() => {
			// svelte-ignore state_snapshot_uncloneable
			{
				// svelte-ignore hydration_html_changed
				$state.snapshot(f);
			}
		},
		() => {
			// svelte-ignore hydration_html_changed
			{
				$state.snapshot(f);
			}
		}
	];
	export function op(i) {
		sites[i]();
	}
</script>

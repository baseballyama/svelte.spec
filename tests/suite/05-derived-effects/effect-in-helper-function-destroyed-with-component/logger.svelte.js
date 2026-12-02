export function useLogger(get) {
	$effect(() => {
		const value = get();
		console.log('run', value);
		return () => console.log('teardown', value);
	});
}

export function f() {
	function a() {}
	return () => {
		function a() {}
	};
}

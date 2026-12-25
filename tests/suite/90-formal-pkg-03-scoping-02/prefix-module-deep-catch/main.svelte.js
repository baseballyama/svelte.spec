function f() {
	return () => {
		try {
			f();
		} catch ($x) {}
	};
}

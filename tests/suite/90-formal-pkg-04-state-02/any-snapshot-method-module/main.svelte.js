class C {
	m() {
		this.x = $state.snapshot({ n: 1 });
	}
}
new C();

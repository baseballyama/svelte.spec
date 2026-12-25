const state = {
	subscribe(run) {
		run((v) => v);
		return () => {};
	}
};

export default state;

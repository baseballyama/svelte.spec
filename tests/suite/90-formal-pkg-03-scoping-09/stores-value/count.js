export const subscribed = [];
export const count = {
	subscribe(run) {
		subscribed.push('count');
		run(5);
		return () => {};
	}
};
